import Reservations.PathNextStraight

/-!
# §6.7. Orienting an arbitrary failed edge on a heavy path

Use the two branches of the heavy forest before any attachments.
If a chord from the ordinary endpoint enters the other branch,
the opposite endpoint must be ordinary and has no reverse chord.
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

def Vacant (q : Schedule R R.children) (H : Labels q.final.card) (J : Finset (Piece n))
    (U X : Piece n) : Prop :=
  ∀ Z ∈ q.neighbors U, Z ≠ X → Z ∉ cluster (q.indexed H) (J.erase U) X

namespace Straight
variable (b : q.Straight H T J)
include b

theorem chord_excludes (a : Interior R.graph (q.indexed H) J U X Y)
    (hz : Z ∈ q.neighbors U) (hne : Z ≠ X) (h : Z ∈ cluster (q.indexed H) (J.erase U) X)
    (hw : W ∈ J.erase U) (he : R.graph.Adj X W) :
    ¬ (remaining (q.indexed H) (J.erase U)).Reachable Y W := by
  obtain ⟨hz',hr⟩ := mem_cluster.mp h
  have hn : Z ∉ usable R.graph J U := by
    rw [a.full,mem_insert,mem_singleton]
    exact not_or.mpr ⟨hne,fun eq => a.separated (eq ▸ hr)⟩
  have forbid := chord_separates (mem_filter.mp b.g.rel.1).2 a.inside a.full
    (mem_erase.mp hz').2 (q.neighbors_mem hz).2 hn
  let C := cluster (q.indexed H) (J.erase U) Y
  have hs : C ⊆ (J.erase U).erase Z := by
    intro V hv
    obtain ⟨hm,hy⟩ := mem_cluster.mp hv
    exact mem_erase.mpr ⟨fun eq => a.separated (hr.trans (eq ▸ hy.symm)),hm⟩
  intro hy
  have hm : W ∈ C := mem_cluster.mpr ⟨hw,hy⟩
  have edge : (remaining R.graph ((J.erase U).erase Z)).Adj X W :=
    ⟨he,mem_erase.mpr ⟨hne.symm,a.flip.right.1⟩,hs hm⟩
  apply forbid
  exact edge.reachable.trans ((cluster_connected (q.indexed H) a.right.1 W hm Y
    (cluster_self _ a.right.1)).mono ((remaining_le b.le C).trans (remaining_mono R.graph hs)))

theorem either (hu : U ∈ J ∩ q.ordinary) (he : (q.indexed H).Adj U X) :
    q.Vacant H J U X ∨ (X ∈ J ∩ q.ordinary ∧ q.Vacant H J X U) := by
  apply or_iff_not_imp_left.mpr
  intro notFree
  rw [Vacant] at notFree
  push Not at notFree
  obtain ⟨Z,hz,hne,h⟩ := notFree
  have hx := (mem_usable.mp (q.basis_core b.g.rel.1 b.base he)).1
  obtain ⟨Y,a,hy⟩ := b.other hu he
  have ox : X ∈ q.ordinary := by
    by_contra no
    obtain ⟨W,hw,ha,_⟩ := neighbor_of_reachable (q.indexed H) (J.erase U)
      (mem_erase.mpr ⟨hne,(mem_cluster.mp h).1⟩) (mem_cluster.mp h).2.symm
    exact (mem_erase.mp (mem_erase.mp hw).2).1
      (b.leaf hu (mem_sdiff.mpr ⟨hx,no⟩) he W (mem_erase.mp (mem_erase.mp hw).2).2 ha)
  refine ⟨mem_inter.mpr ⟨hx,ox⟩,?_⟩
  intro W hw hwu hm
  obtain ⟨V,hv,ha,hr⟩ := neighbor_of_reachable (q.indexed H) (J.erase X)
    (mem_erase.mpr ⟨hwu,(mem_cluster.mp hm).1⟩) (mem_cluster.mp hm).2.symm
  have eq := (a.limited _ (mem_erase.mp (mem_erase.mp hv).2).2 ha).resolve_left
    (mem_erase.mp (mem_erase.mp hv).2).1
  subst V
  exact b.chord_excludes a hz hne h (mem_erase.mpr ⟨hwu,(mem_erase.mp (mem_cluster.mp hm).1).2⟩)
    (q.neighbors_mem hw).2 (hr.symm.mono (remaining_mono _ (erase_subset_erase _ (erase_subset _ _))))

end Straight
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.Straight.either
