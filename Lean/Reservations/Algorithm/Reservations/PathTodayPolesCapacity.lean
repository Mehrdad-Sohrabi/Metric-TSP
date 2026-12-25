import Reservations.PathTodayPoles

/-!
# §6.7. Marks on two poles and their isolates

Count directed contacts between the two subsets of terminals in both
directions. Every isolate has at least two usable neighbours, or three if
marked. Each marked pole can meet at most one isolate, since two of its
three usable neighbours already lie in distinct strings.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Exposure
set_option maxHeartbeats 3000000
set_option maxRecDepth 7500
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J A : Finset (Piece n)} {U V W : Piece n}

namespace TwoPoles
variable (g : q.TwoPoles J)
include g

theorem isolate_contacts (hw : W ∈ q.isolates J) :
    2 + (if W ∈ q.marked J then 1 else 0) ≤ (q.isolates J).card-1 +
      ((q.twoTerminals J).filter ((core R.graph J).Adj W)).card := by
  have h : usable R.graph J W ⊆ (q.isolates J).erase W ∪
      (q.twoTerminals J).filter ((core R.graph J).Adj W) := by
    intro Y hy
    obtain ⟨hY,ha⟩ := mem_usable.mp hy
    by_cases hi : Y ∈ q.isolates J
    · exact mem_union_left _ (mem_erase.mpr ⟨ha.1.ne.symm,hi⟩)
    have ho := disjoint_left.mp (mem_filter.mp hw).2 hy
    exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hY,ho⟩,hi⟩,ha⟩)
  have hc := (card_le_card h).trans (card_union_le _ _)
  rw [card_erase_of_mem hw] at hc
  refine le_trans ?_ hc
  split
  · rename_i hm
    exact (mem_filter.mp hm).2.2.2.1.ge
  exact (mem_filter.mp g.rel.1).2.two (mem_sdiff.mp (mem_filter.mp hw).1).1

theorem pole_contacts (hm : 2 ≤ (q.strings J).card) (hv : V ∈ q.twoTerminals J) :
    ((q.isolates J).filter ((core R.graph J).Adj V)).card +
      ((q.isolates J).card-1)*(if V ∈ q.marked J then 1 else 0) ≤ (q.isolates J).card := by
  split
  · rename_i mark
    obtain ⟨A,ha,B,hb,ne⟩ := one_lt_card.mp hm
    obtain ⟨U,hu,h₁⟩ := g.hits ha hv
    obtain ⟨W,hw,h₂⟩ := g.hits hb hv
    have hne : U ≠ W := by
      rintro rfl
      exact ne ((component_eq ha hu).trans (component_eq hb hw).symm)
    let D := (q.isolates J).filter ((core R.graph J).Adj V)
    have hs : D ∪ {U,W} ⊆ usable R.graph J V := by
      refine union_subset ?_ (insert_subset ?_ (singleton_subset_iff.mpr ?_))
      · intro X hx
        obtain ⟨hi,hadj⟩ := mem_filter.mp hx
        exact mem_usable.mpr ⟨(mem_sdiff.mp (mem_filter.mp hi).1).1,hadj⟩
      · exact mem_usable.mpr ⟨(mem_inter.mp (component_sub ha hu)).1,h₁.symm⟩
      exact mem_usable.mpr ⟨(mem_inter.mp (component_sub hb hw)).1,h₂.symm⟩
    have hd : Disjoint D {U,W} := by
      refine disjoint_left.mpr fun Y hy he => ?_
      have ho := (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hy).1).1).2
      rcases mem_insert.mp he with rfl|h
      · exact ho (mem_inter.mp (component_sub ha hu)).2
      rw [mem_singleton] at h
      exact ho (h.symm ▸ (mem_inter.mp (component_sub hb hw)).2)
    have hc := card_le_card hs
    rw [card_union_of_disjoint hd,card_pair hne,(mem_filter.mp mark).2.2.2.1] at hc
    have := g.many
    dsimp only [D] at hc
    omega
  simpa only [mul_zero,add_zero] using
    (card_le_card (filter_subset ((core R.graph J).Adj V) (q.isolates J)))

theorem mark_capacity (hm : 2 ≤ (q.strings J).card) :
    ((q.isolates J).card = 2 → (q.marked J).card ≤ 2) ∧
    ((q.isolates J).card = 3 → (q.marked J).card ≤ 4) := by
  have hi := sum_le_sum fun W hw => g.isolate_contacts (W:=W) hw
  have hp := sum_le_sum fun V hv => g.pole_contacts hm (V:=V) hv
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul,
    ← card_filter,filter_mem_eq_inter,← directed_count] at hi
  rw [sum_add_distrib,← mul_sum,← card_filter,filter_mem_eq_inter,sum_const,smul_eq_mul,
    g.two,← directed_count,directed_swap_card] at hp
  have hs : q.marked J ⊆ q.terminals J := by
    intro V hv
    obtain ⟨hv,ho,_⟩ := mem_filter.mp hv
    exact mem_sdiff.mpr ⟨hv,(mem_sdiff.mp ho).2⟩
  have h₀ : (q.isolates J ∩ q.marked J).card ≤ (q.isolates J).card :=
    card_le_card inter_subset_left
  have h₁ : (q.isolates J ∩ q.marked J).card + (q.twoTerminals J ∩ q.marked J).card =
      (q.marked J).card := by
    have he : (q.twoTerminals J ∩ q.marked J) = q.marked J \ q.isolates J := by
      ext V
      simp only [twoTerminals,mem_sdiff,mem_inter]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hs h.1,h.2⟩,h.1⟩⟩
    rw [he,inter_comm,add_comm,card_sdiff_add_card_inter]
  constructor <;> intro h <;> rw [h] at hi hp h₀ <;> omega

end TwoPoles
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.TwoPoles.mark_capacity
