import Reservations.PathExits

/-!
# Selected components and unabsorbed isolates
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

def selected (G : SimpleGraph V) (J U : Finset V) :=
  (clusters G J).filter fun C => (C \ U).Nonempty

def unabsorbed (G : SimpleGraph V) (J U : Finset V) :=
  U.filter fun u => cluster G J u ⊆ U

def SimpleOutside (G : SimpleGraph V) (J U : Finset V) :=
  ∀ C ∈ clusters G J, C ⊆ U → C.card = 1

theorem mem_selected : C ∈ selected G J U ↔ C ∈ clusters G J ∧ (C \ U).Nonempty := mem_filter

theorem selected_image (G : SimpleGraph V) (J U : Finset V) :
    selected G J U = (J \ U).image (cluster G J) := by
  ext C
  rw [mem_selected,mem_image]
  constructor
  · rintro ⟨hc,u,hu⟩
    obtain ⟨hu,hn⟩ := mem_sdiff.mp hu
    exact ⟨u,mem_sdiff.mpr ⟨component_sub hc hu,hn⟩,(component_eq hc hu).symm⟩
  rintro ⟨u,hu,rfl⟩
  obtain ⟨hu,hn⟩ := mem_sdiff.mp hu
  exact ⟨mem_image_of_mem _ hu,u,mem_sdiff.mpr ⟨cluster_self _ hu,hn⟩⟩

theorem monotone_cluster (h : G ≤ H) (u : V) : cluster G J u ⊆ cluster H J u := by
  intro v hv
  obtain ⟨hv,he⟩ := mem_cluster.mp hv
  exact mem_cluster.mpr ⟨hv,he.mono (remaining_le h J)⟩

theorem unabsorbed_subset (h : G ≤ H) : unabsorbed H J U ⊆ unabsorbed G J U := by
  intro v hv
  obtain ⟨hv,he⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨hv,(monotone_cluster h _).trans he⟩

theorem selected_count_le (h : G ≤ H) (J U : Finset V) :
    (selected H J U).card ≤ (selected G J U).card := by
  let f (C : Finset V) := if h : C.Nonempty then cluster H J h.choose else ∅
  have hs : selected H J U ⊆ (selected G J U).image f := by
    rw [selected_image,selected_image]
    intro C hc
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hc
    have hn : (cluster G J u).Nonempty := ⟨u,cluster_self _ (mem_sdiff.mp hu).1⟩
    refine mem_image.mpr ⟨cluster G J u,mem_image_of_mem _ hu,?_⟩
    unfold f
    rw [dite_eq_left hn]
    exact (cluster_eq (monotone_cluster h _ hn.choose_spec)).symm
  exact (card_le_card hs).trans card_image_le

theorem omitted_eq (hu : U ⊆ J) (hs : SimpleOutside G J U) :
    clusters G J \ selected G J U = (unabsorbed G J U).image (fun u => {u}) := by
  ext C
  rw [mem_sdiff,mem_selected,mem_image]
  constructor
  · rintro ⟨hc,hn⟩
    have hsub : C ⊆ U := by
      intro v hv
      exact by_contra fun h => hn ⟨hc,v,mem_sdiff.mpr ⟨hv,h⟩⟩
    obtain ⟨v,rfl⟩ := card_eq_one.mp (hs C hc hsub)
    have hv := mem_singleton_self v
    exact ⟨v,mem_filter.mpr ⟨hsub hv,(component_eq hc hv) ▸ hsub⟩,rfl⟩
  rintro ⟨u,h,rfl⟩
  obtain ⟨hu',hc⟩ := mem_filter.mp h
  have hm : cluster G J u ∈ clusters G J := mem_image_of_mem _ (hu hu')
  have he : cluster G J u = {u} := by
    obtain ⟨v,hv⟩ := card_eq_one.mp (hs _ hm hc)
    have hh := cluster_self G (hu hu')
    rw [hv,mem_singleton] at hh
    exact hv.trans (congrArg (fun x => ({x} : Finset V)) hh.symm)
  rw [← he]
  exact ⟨hm,fun h => by simpa [sdiff_eq_empty_iff_subset.mpr hc] using h.2⟩

theorem selected_card (hu : U ⊆ J) (hs : SimpleOutside G J U) :
    (clusters G J).card = (selected G J U).card + (unabsorbed G J U).card := by
  have hh := card_sdiff_add_card_eq_card (show selected G J U ⊆ clusters G J from filter_subset _ _)
  rw [omitted_eq hu hs,card_image_of_injective _ (by
    intro a b h
    change ({a} : Finset V) = {b} at h
    exact mem_singleton.mp (show a ∈ ({b} : Finset V) by rw [← h]; simp)),add_comm] at hh
  exact hh.symm

end Reservations.Bands.Residual
