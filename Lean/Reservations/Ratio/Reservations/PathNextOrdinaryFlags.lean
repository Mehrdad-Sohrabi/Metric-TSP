import Reservations.PathNextSecondVoid

/-!
# §6.7. All eight flags are ordinary and each carries its full pair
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

namespace TwoLeaves
variable (g : q.TwoLeaves H T J)
include g

theorem terminal_total : (∑ U ∈ q.terminals J, q.valence H U) = 4 := by
  have hd : Disjoint (J ∩ q.ordinary) (q.terminals J) :=
    disjoint_left.mpr fun _ hu hv => (mem_sdiff.mp hv).2 (mem_inter.mp hu).2
  have eq : (J ∩ q.ordinary) ∪ q.terminals J = J := by
    ext V
    simp only [mem_union,mem_inter,terminals,mem_sdiff]
    tauto
  have h₁ := q.valence_sum (g.hh.1.sub.trans inter_subset_right)
  have h₂ := sum_union (f:=q.valence H) hd
  rw [eq,q.heavy_incidence g.hh.1,h₁] at h₂
  have s := q.inside_count g.rel.1 g.hh
  have a := q.rank_excess g.rel g.hh.1 g.tree g.keep
  have b := q.completion_count g.rel.1 g.hh.1 g.tree g.keep
  have := q.basis_card (mem_filter.mp g.rel.1).1 g.tree
  have := card_sdiff_add_card_eq_card g.keep
  have := g.six
  have := g.iso
  have := g.two
  have := g.zero
  have co : (q.terminals J).card + (J ∩ q.ordinary).card = J.card :=
    card_sdiff_add_card_inter ..
  omega

theorem terminal_small (hu : U ∈ q.terminals J) : q.valence H U ≤ 1 := by
  let f (V) := if V ∈ q.isolates J then (0:ℕ) else 1
  have lower (V) (hv : V ∈ q.terminals J) : f V ≤ q.valence H V := by
    unfold f
    split
    · exact Nat.zero_le _
    next hn => exact positive_off_isolate g.rel g.hh.1 (mem_sdiff.mp hv).1 hn
  by_contra! big
  have hu' : f U ≤ 1 := by unfold f; split <;> decide
  have h := sum_lt_sum (s:=q.terminals J) lower ⟨U,hu,hu'.trans_lt big⟩
  have eq : (∑ V ∈ q.terminals J, f V) + (q.isolates J).card = (q.terminals J).card := by
    have hc : (q.terminals J).filter (fun V => V ∈ q.isolates J) = q.isolates J :=
      by rw [filter_mem_eq_inter,inter_eq_right.mpr (show q.isolates J ⊆ q.terminals J from filter_subset _ _)]
    conv_lhs => rhs; rw [← hc,card_filter]
    rw [← sum_add_distrib,card_eq_sum_ones (q.terminals J)]
    exact sum_congr rfl fun V _ => by unfold f; split <;> simp
  rw [g.terminal_total] at h
  rw [g.iso,g.six] at eq
  omega

theorem terminal_clear (hu : U ∈ q.terminals J) : q.flags H T U = ∅ := by
  by_cases hi : U ∈ q.isolates J
  · have h₀ : q.valence H U = 0 := Nat.eq_zero_of_le_zero
      ((card_le_card (q.linksAt_mono g.hh.1.sub U)).trans_eq (isolated_valence_zero g.rel.1 hi))
    rw [flags,card_eq_zero.mp h₀,ite_self]
  have h₁ := positive_off_isolate g.rel g.hh.1 (mem_sdiff.mp hu).1 hi
  have h₂ : q.valence T U ≤ q.valence H U := by
    by_contra! big
    have hit : U ∈ q.terminalContacts H T J := mem_filter.mpr ⟨hu,h₁,big⟩
    exact notMem_empty U (card_eq_zero.mp g.no ▸ hit)
  exact ite_eq_right fun h => by have := g.terminal_small hu; omega

theorem ordinary_cover : H \ q.trialEdges T J = (J ∩ q.ordinary).biUnion (q.flags H T) := by
  rw [g.cover]
  refine Subset.antisymm ?_ (biUnion_subset_biUnion_of_subset_left _ inter_subset_left)
  intro e he
  obtain ⟨U,hu,h⟩ := mem_biUnion.mp he
  refine mem_biUnion.mpr ⟨U,mem_inter.mpr ⟨hu,?_⟩,h⟩
  by_contra no
  rw [g.terminal_clear (mem_sdiff.mpr ⟨hu,no⟩)] at h
  exact notMem_empty _ h

theorem flags_disjoint :
    ((J ∩ q.ordinary : Finset (Piece n)) : Set (Piece n)).PairwiseDisjoint (q.flags H T) :=
  fun _ hu _ hv ne => g.disjoint (mem_inter.mp hu).1 (mem_inter.mp hv).1 ne

end TwoLeaves
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.TwoLeaves.ordinary_cover
