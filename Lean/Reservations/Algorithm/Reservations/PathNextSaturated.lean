import Reservations.PathNextTwoOnly
import Reservations.SoftNextSixMarked

/-!
# §6.7. Equality in the flag count with two isolated terminals
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 3400000
set_option maxRecDepth 7600
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J I : Finset (Piece n)} {U V W X Y Z C : Piece n}
  {H T : Labels q.final.card} {e : Label q.final.card}

structure TwoLeaves (q : Schedule R R.children) (H T : Labels q.final.card)
    (J : Finset (Piece n)) : Prop where
  rel : q.relevant J
  hh : q.First H J
  tree : Forest T (q.blockEdges J)
  keep : H ⊆ T
  six : (q.terminals J).card = 6
  iso : (q.isolates J).card = 2
  two : (q.heavyClasses H J).card = 2
  zero : q.cycles J = 0
  missed : (H \ q.trialEdges T J).card = 8
  no : (q.terminalContacts H T J).card = 0

namespace TwoLeaves
variable (g : q.TwoLeaves H T J)
include g

theorem flag_sum :
    (∑ U ∈ J, (q.flags H T U).card) = 8 ∧
    ∀ U ∈ J, (q.flags H T U).card + 2*(if U ∈ q.ordinary then q.valence H U else 1) =
      2*q.valence T U := by
  have he := (card_le_card (q.missed_flags g.rel.1 g.hh.1 g.tree g.keep)).trans card_biUnion_le
  have eq (U) (hu : U ∈ J) := q.flag_valence g.rel.1 g.hh.1 g.tree g.keep hu
  have hh := sum_le_sum (s:=J) eq
  rw [sum_add_distrib,← mul_sum,q.flag_total g.hh.1,← mul_sum,q.valence_sum g.tree.sub] at hh
  have ht := q.basis_card (mem_filter.mp g.rel.1).1 g.tree
  have ci := q.inside_count g.rel.1 g.hh
  have co : (q.terminals J).card + (J ∩ q.ordinary).card = J.card := card_sdiff_add_card_inter ..
  have hK := card_sdiff_add_card_eq_card g.keep
  have hr := q.rank_excess g.rel g.hh.1 g.tree g.keep
  have := g.six
  have := g.zero
  have := g.missed
  refine ⟨by omega,?_⟩
  intro U hu
  by_contra ne
  have hs := sum_lt_sum (s:=J) eq ⟨U,hu,lt_of_le_of_ne (eq U hu) ne⟩
  rw [sum_add_distrib,← mul_sum,q.flag_total g.hh.1,← mul_sum,q.valence_sum g.tree.sub] at hs
  omega

theorem cover : H \ q.trialEdges T J = J.biUnion (q.flags H T) :=
  eq_of_subset_of_card_le (q.missed_flags g.rel.1 g.hh.1 g.tree g.keep)
    (card_biUnion_le.trans (by rw [g.flag_sum.1,g.missed]))

theorem disjoint (hu : U ∈ J) (hv : V ∈ J) (ne : U ≠ V) :
    Disjoint (q.flags H T U) (q.flags H T V) := by
  refine disjoint_left.mpr fun e he he' => ?_
  let L := (J.erase U).biUnion (q.flags H T)
  have h₀ : e ∈ L := mem_biUnion.mpr ⟨V,mem_erase.mpr ⟨ne.symm,hv⟩,he'⟩
  have h₁ := card_pos.mpr (show (q.flags H T U ∩ L).Nonempty from ⟨_,mem_inter.mpr ⟨he,h₀⟩⟩)
  have h₂ := card_union_add_card_inter (q.flags H T U) L
  have h₃ : L.card ≤ ∑ V ∈ J.erase U, (q.flags H T V).card := card_biUnion_le
  have h₄ := g.flag_sum.1
  rw [← add_sum_erase _ _ hu] at h₄
  have h₅ := g.missed
  rw [g.cover] at h₅
  conv_lhs at h₅ => rw [← insert_erase hu,biUnion_insert]
  unfold L at h₁ h₂ h₃
  omega

theorem all_heavy : H = q.heavyPool J :=
  eq_of_subset_of_card_le g.hh.1.sub (by
    have := q.cycles_eq g.rel g.hh.1
    have := g.zero
    omega)

end TwoLeaves
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.TwoLeaves.disjoint
