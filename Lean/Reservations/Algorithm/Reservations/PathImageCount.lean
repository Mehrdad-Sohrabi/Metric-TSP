import Reservations.PathSelected

/-!
# Uncounted terminal incidence on the selected components
A component is selected if it contains a counted terminal or an
ordinary vertex. Counting only these components avoids counting an
isolated uncounted terminal as an image of a selected component.
-/
noncomputable section
namespace Reservations.Bands.Residual
open Finset Classical RecursiveTSP.Price.Exposure
set_option maxHeartbeats 1500000

variable {V : Type*} [DecidableEq V] {G H : SimpleGraph V}
  {J U C D : Finset V} {u v : V}

theorem selected_terms (G : SimpleGraph V) (hu : U ⊆ J) :
    (∑ C ∈ selected G J U, (C ∩ U).card) + (unabsorbed G J U).card = U.card := by
  have hd : (↑(selected G J U) : Set (Finset V)).PairwiseDisjoint (fun C => C ∩ U) := by
    intro C hC D hD hne
    exact disjoint_left.mpr fun _ h₁ h₂ => hne
      ((component_eq (mem_selected.mp hC).1 (mem_inter.mp h₁).1).trans
        (component_eq (mem_selected.mp hD).1 (mem_inter.mp h₂).1).symm)
  have he : (selected G J U).biUnion (fun C => C ∩ U) = U \ unabsorbed G J U := by
    ext u
    rw [mem_biUnion,mem_sdiff,unabsorbed,mem_filter]
    constructor
    · rintro ⟨C,hC,hh⟩
      obtain ⟨h,h'⟩ := mem_inter.mp hh
      obtain ⟨hc,a,ha⟩ := mem_selected.mp hC
      rw [← component_eq hc h]
      exact ⟨h',fun h => (mem_sdiff.mp ha).2 (h.2 (mem_sdiff.mp ha).1)⟩
    rintro ⟨h,h'⟩
    have hn : ¬cluster G J u ⊆ U := fun he => h' ⟨h,he⟩
    obtain ⟨a,ha,ha'⟩ := Set.not_subset.mp hn
    exact ⟨cluster G J u,mem_selected.mpr ⟨mem_image_of_mem _ (hu h),a,mem_sdiff.mpr ⟨ha,ha'⟩⟩,
      mem_inter.mpr ⟨cluster_self _ (hu h),h⟩⟩
  rw [← card_biUnion hd,he,card_sdiff_add_card_eq_card (show unabsorbed G J U ⊆ U from filter_subset _ _)]

theorem two_exits (h : Biconnected G J) (g : Retains G H J U)
    (hs : U ⊆ J) (hU : 2 ≤ U.card) :
    2*(selected H J U).card + (unabsorbed H J U).card ≤ U.card := by
  have hh := sum_le_sum (s := selected H J U) fun C hC =>
    selected_exits h g (mem_selected.mp hC).1 hs hU (mem_selected.mp hC).2
  rw [sum_const,smul_eq_mul,mul_comm] at hh
  exact (add_le_add hh le_rfl).trans_eq (selected_terms H hs)

end Reservations.Bands.Residual
