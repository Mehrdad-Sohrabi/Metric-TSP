import Reservations.PathRankBounds

/-!
# Two simultaneous ranks on the direct edges
H is a heavy forest and S the star forest after its contraction.
A prioritizes direct edges. T prioritizes stars. Losing a star in A
corresponds exactly to gaining a direct edge.
-/
noncomputable section
namespace Reservations.Paths.Graphic
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price
set_option maxHeartbeats 1800000

variable {m : ℕ} {F H A T B S : Labels m} {h : Vec m}

structure Setting (F H S B : Labels m) : Prop where
  graph : F ⊆ TSPGap.edgeFinset m
  sub : H ∪ S ∪ B ⊆ F
  distinct : Disjoint H S
  separate : Disjoint (H ∪ S) B
  stars : (edgeGraph (H ∪ S)).IsAcyclic

structure Twins (F H S B : Labels m) (h : Vec m) (A T : Labels m) : Prop extends Setting F H S B where
  first : Greedy A F H B (H ∪ S ∪ B) h
  second : Greedy T F (H ∪ S) B (H ∪ S ∪ B) h

namespace Setting
variable (g : Setting F H S B)
include g

theorem heavy : H ⊆ F := subset_union_left.trans (subset_union_left.trans g.sub)
theorem star : S ⊆ F := subset_union_right.trans (subset_union_left.trans g.sub)
theorem direct : B ⊆ F := subset_union_right.trans g.sub
theorem both : H ∪ S ⊆ F := subset_union_left.trans g.sub
theorem HS : (edgeGraph H).IsAcyclic := isAcyclic_of_subset subset_union_left g.stars
theorem HB : Disjoint H B := g.separate.mono_left subset_union_left
theorem SB : Disjoint S B := g.separate.mono_left subset_union_right

theorem twins (h : Vec m) : ∃ A T, Twins F H S B h A T := by
  obtain ⟨A,hA⟩ := greedy g.graph
    (show H ∪ B ⊆ H ∪ S ∪ B from union_subset_union subset_union_left Subset.rfl) g.sub h
  obtain ⟨T,hT⟩ := greedy g.graph (show H ∪ S ∪ B ⊆ H ∪ S ∪ B from Subset.rfl) g.sub h
  exact ⟨A,T,g,hA,hT⟩

end Setting

namespace Twins
variable (g : Twins F H S B h A T)
include g

theorem first_sub : H ⊆ A := g.first.contains g.graph g.heavy g.first.pre g.HS
theorem second_sub : H ∪ S ⊆ T := g.second.contains g.graph g.both g.second.pre g.stars

theorem rank_B (x : ℝ) : ((above (A ∩ B) h x).card:ℝ) = rank H (above B h x) :=
  g.first.prefix_card g.graph g.heavy g.direct g.HB x

theorem rank_S (x : ℝ) : ((above (T ∩ B) h x).card:ℝ) = rank (H ∪ S) (above B h x) :=
  g.second.prefix_card g.graph g.both g.direct g.separate x

theorem dominance (x : ℝ) :
    ((above (T ∩ B) h x).card:ℝ) ≤ (above (A ∩ B) h x).card := by
  rw [g.rank_B,g.rank_S]
  have h : above B h x ⊆ B := filter_subset _ _
  exact contract_le g.graph g.both (h.trans g.direct) (g.separate.mono_right h) g.stars

theorem lost :
    ((A ∩ B).card:ℝ) = (T ∩ B).card + ((S \ A).card:ℝ) := by
  have h₁ := (g.first.restrict g.first.mid).count (g.sub.trans g.graph)
  have h₂ := (g.second.restrict g.second.mid).count (g.sub.trans g.graph)
  rw [inter_union_distrib_left,card_union_of_disjoint
    (g.separate.mono inter_subset_right inter_subset_right),inter_union_distrib_left,
    inter_eq_right.mpr g.first_sub,card_union_of_disjoint
    (g.distinct.mono_right inter_subset_right)] at h₁
  rw [inter_union_distrib_left,card_union_of_disjoint
    (g.separate.mono inter_subset_right inter_subset_right),inter_eq_right.mpr g.second_sub,
    card_union_of_disjoint g.distinct] at h₂
  have hs : ((S \ A).card:ℝ)+((A ∩ S).card:ℝ) = S.card := by
    rw [inter_comm]
    exact_mod_cast card_sdiff_add_card_inter S A
  simp only [Nat.cast_add] at h₁ h₂
  linarith only [h₁,h₂,hs]

end Twins
end Reservations.Paths.Graphic
