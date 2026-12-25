import RecursiveTSP.Contraction

/-!
# Nonseparating pairs in a cyclic block

Fix a vertex and a distinct anchor. Among the neighbors other than the
anchor, maximize the size of the component containing that anchor after
deleting the pair. A different component would contain a replacement
neighbor whose deletion strictly enlarges the anchor component.
-/
noncomputable section
namespace RecursiveTSP.Price.Exposure
open Finset Classical

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {J : Finset V}
  {u v w : V}

structure Biconnected (G : SimpleGraph V) (J : Finset V) : Prop where
  size : 3 ≤ J.card
  connected : connectedOn G J
  erase : ∀ u ∈ J, connectedOn G (J.erase u)

def usable (G : SimpleGraph V) (J : Finset V) (u : V) :=
  J.filter fun v => G.Adj u v ∧ connectedOn G ((J.erase u).erase v)

theorem mem_usable : v ∈ usable G J u ↔
    v ∈ J ∧ G.Adj u v ∧ connectedOn G ((J.erase u).erase v) := mem_filter

theorem usable_symm (hu : u ∈ J) (h : v ∈ usable G J u) : u ∈ usable G J v := by
  obtain ⟨_,he,hc⟩ := mem_usable.mp h
  exact mem_usable.mpr ⟨hu,he.symm,by rw [erase_right_comm]; exact hc⟩

namespace Biconnected
variable (b : Biconnected G J)
include b

theorem third (hu : u ∈ J) (hv : v ∈ J) (hne : u ≠ v) : ((J.erase u).erase v).Nonempty := by
  have h := card_erase_add_one hu
  have h' := card_erase_add_one (show v ∈ J.erase u from mem_erase.mpr ⟨hne.symm,hv⟩)
  have hs := b.size
  exact card_pos.mp (by omega)

theorem touch (hu : u ∈ J) (hv : v ∈ J) (hne : u ≠ v)
    (hw : w ∈ (J.erase u).erase v) :
    ∃ a ∈ (J.erase u).erase v, G.Adj u a ∧
      (remaining G ((J.erase u).erase v)).Reachable w a := by
  rw [erase_right_comm] at hw ⊢
  exact neighbor_of_reachable G _ hw
    (b.erase v hv w (mem_erase.mp hw).2 u (mem_erase.mpr ⟨hne,hu⟩))

theorem other (hu : u ∈ J) (hw : w ∈ J.erase u) :
    ∃ v ∈ usable G J u, v ≠ w := by
  let L := J.erase u
  let C := fun a => cluster G (L.erase a) w
  let D := (L.erase w).filter (G.Adj u)
  have hn : D.Nonempty := by
    obtain ⟨hne,hw'⟩ := mem_erase.mp hw
    obtain ⟨z,hz⟩ := b.third hu hw' hne.symm
    obtain ⟨a,ha,hadj,_⟩ := b.touch hu hw' hne.symm hz
    exact ⟨a,mem_filter.mpr ⟨ha,hadj⟩⟩
  obtain ⟨v,hv,hmax⟩ := exists_max_image D (fun a => (C a).card) hn
  obtain ⟨hvw,hvL⟩ := mem_erase.mp (mem_filter.mp hv).1
  obtain ⟨hvu,hvJ⟩ := mem_erase.mp hvL
  have hw' : w ∈ L.erase v := mem_erase.mpr ⟨hvw.symm,hw⟩
  have hwC : w ∈ C v := cluster_self _ hw'
  have hc : connectedOn G (C v) := cluster_connected _ hw'
  refine ⟨v,mem_usable.mpr ⟨hvJ,(mem_filter.mp hv).2,?_⟩,hvw⟩
  suffices he : L.erase v = C v by
    change connectedOn G (L.erase v)
    rwa [he]
  refine Subset.antisymm ?_ (filter_subset _ _)
  intro z hz
  by_contra zmiss
  obtain ⟨t,ht,hadj,hzt⟩ := b.touch hu hvJ hvu.symm hz
  have htC : t ∉ C v := fun h => zmiss
    (mem_cluster.mpr ⟨hz,(mem_cluster.mp h).2.trans hzt.symm⟩)
  have htL : t ∈ L := (mem_erase.mp ht).2
  have htD : t ∈ D := mem_filter.mpr
    ⟨mem_erase.mpr ⟨fun h => htC (h.symm ▸ hwC),htL⟩,hadj⟩
  have hst : C v ⊆ L.erase t := by
    intro a ha
    exact mem_erase.mpr ⟨fun h => htC (h ▸ ha),(mem_erase.mp (mem_cluster.mp ha).1).2⟩
  have hsub : C v ⊆ C t := fun a ha => mem_cluster.mpr
    ⟨hst ha,(hc w hwC a ha).mono (remaining_mono _ hst)⟩
  obtain ⟨a,ha,hva,hwa⟩ := neighbor_of_reachable G L hw' (b.erase u hu w hw v hvL)
  have haC := hsub (mem_cluster.mpr ⟨ha,hwa⟩)
  have hvt : v ∈ L.erase t := mem_erase.mpr ⟨(mem_erase.mp ht).1.symm,hvL⟩
  have hed : (remaining G (L.erase t)).Adj a v := ⟨hva.symm,(mem_cluster.mp haC).1,hvt⟩
  have hvC : v ∈ C t := mem_cluster.mpr ⟨hvt,(mem_cluster.mp haC).2.trans hed.reachable⟩
  exact (not_lt.mpr (hmax t htD)) (card_lt_card (show C v ⊂ C t from
    ⟨hsub,fun h => (mem_erase.mp (mem_cluster.mp (h hvC)).1).1 rfl⟩))

theorem two (hu : u ∈ J) : 2 ≤ (usable G J u).card := by
  have hs := b.size
  have h := card_erase_add_one hu
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (J.erase u).card by omega)
  obtain ⟨v,hv,-⟩ := b.other hu hw
  obtain ⟨hvJ,he,-⟩ := mem_usable.mp hv
  obtain ⟨a,ha,hne⟩ := b.other hu (mem_erase.mpr ⟨he.ne.symm,hvJ⟩)
  exact one_lt_card.mpr ⟨a,ha,v,hv,hne⟩

end Biconnected
end RecursiveTSP.Price.Exposure
