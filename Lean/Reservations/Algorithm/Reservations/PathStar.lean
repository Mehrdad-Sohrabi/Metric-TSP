import Reservations.PathImageCount

/-!
# The effect of star contractions on selected components
A lift of each absorbed isolate to its owner leaves all selected
representatives fixed. This preserves their number of components.
-/
noncomputable section
namespace Reservations.Bands.Residual
open Finset Classical RecursiveTSP.Price.Exposure
set_option maxHeartbeats 1600000

variable {V : Type*} [DecidableEq V] {G H S : SimpleGraph V}
  {J U C D : Finset V} {u v : V}

theorem outside_singleton
    (he : ∀ u ∈ U, ∀ v ∈ U, G.Adj u v → ∃ w ∈ J \ U, (remaining G J).Reachable u w) :
    SimpleOutside G J U := by
  intro C hc h
  obtain ⟨u,hu⟩ := component_nonempty hc
  by_contra hne
  have hs : {u} ⊂ C :=
    ⟨singleton_subset_iff.mpr hu,fun he' => hne (by rw [Subset.antisymm he' (singleton_subset_iff.mpr hu),
      card_singleton])⟩
  obtain ⟨a,ha,b,hb,hab,_⟩ := cross_of_connected (component_connected hc) hs ⟨u,mem_singleton_self _⟩
  obtain ⟨w,hw,hr⟩ := he _ (h (hs.1 ha)) _ (h hb) hab
  rw [component_eq hc hb] at h
  exact (mem_sdiff.mp hw).2 (h (mem_cluster.mpr ⟨(mem_sdiff.mp hw).1,
    ((show (remaining G J).Adj a b from ⟨hab,component_sub hc (hs.1 ha),component_sub hc hb⟩).reachable.symm).trans hr⟩))

theorem outside_independent (he : ∀ u ∈ U, ∀ v ∈ U, ¬G.Adj u v) :
    SimpleOutside G J U :=
  outside_singleton fun u hu v hv h => (he u hu v hv h).elim

structure StarLift (H S : SimpleGraph V) (J U : Finset V) where
  owner : V → V
  sub : H ≤ S
  fixed : ∀ v ∈ J \ U, owner v = v
  lift : ∀ u ∈ J, ∀ v ∈ J, S.Adj u v → (remaining H J).Reachable (owner u) (owner v)

namespace StarLift
variable (E : StarLift H S J U)
include E

theorem lifted (hu : u ∈ J \ U) (hv : v ∈ J \ U)
    (h : (remaining S J).Reachable u v) : (remaining H J).Reachable u v := by
  have hh := propagate_reachable h (fun w => (remaining H J).Reachable (E.owner u) (E.owner w))
    (.refl _) (fun a b h he => h.trans (E.lift a he.2.1 b he.2.2 he.1))
  rwa [E.fixed u hu,E.fixed v hv] at hh

theorem count : (selected S J U).card = (selected H J U).card := by
  refine le_antisymm (selected_count_le E.sub _ _) ?_
  let f (C : Finset V) :=
    if h : (C \ U).Nonempty then cluster H J h.choose else ∅
  have hs : selected H J U ⊆ (selected S J U).image f := by
    rw [selected_image,selected_image]
    intro C hc
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hc
    have hn : (cluster S J a \ U).Nonempty :=
      ⟨a,mem_sdiff.mpr ⟨cluster_self _ (mem_sdiff.mp ha).1,(mem_sdiff.mp ha).2⟩⟩
    refine mem_image.mpr ⟨cluster S J a,mem_image_of_mem _ ha,?_⟩
    unfold f
    rw [dite_eq_left hn]
    obtain ⟨hz,hz'⟩ := mem_sdiff.mp hn.choose_spec
    obtain ⟨hz,hr⟩ := mem_cluster.mp hz
    exact (cluster_eq (mem_cluster.mpr
      ⟨hz,E.lifted ha (mem_sdiff.mpr ⟨hz,hz'⟩) hr⟩)).symm
  exact (card_le_card hs).trans card_image_le

end StarLift
end Reservations.Bands.Residual
