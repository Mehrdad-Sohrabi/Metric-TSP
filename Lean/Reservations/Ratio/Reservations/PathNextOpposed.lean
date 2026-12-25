import Reservations.PathNextScope

/-!
# §6.7. Opposing chords in the tree with its attachments

At an ordinary vertex U with heavy neighbour X, suppose a chord
lands in X's branch of T-U. Then no other tree neighbour V of U
can be reached from X after deleting U and that chord's far end.
The proof uses the strict order of the separating neighbours of U.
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

namespace Straight
variable (b : q.Straight H T J)
include b

theorem block_tree : q.indexed T ≤ R.graph :=
  q.indexed_le (b.tree.sub.trans (q.block_sub J))

theorem branch_blocks (hu : U ∈ J ∩ q.ordinary) (ha : (q.indexed H).Adj U X)
    (hz : Z ∈ q.neighbors U) (hne : Z ≠ X)
    (hin : Z ∈ cluster (q.indexed T) (J.erase U) X)
    (hv : V ∈ J.erase U) (hadj : (q.indexed T).Adj U V) (hvx : V ≠ X) :
    ¬ (remaining R.graph ((J.erase U).erase Z)).Reachable X V := by
  obtain ⟨Y,a,hy⟩ := b.other hu ha
  let C := cluster (q.indexed T) (J.erase U) X
  have hx := a.flip.right.1
  have h₁ := q.indexed_forest b.tree.acyclic
  have h₂ := q.indexed_mono b.keeps ha
  have hc := (mem_filter.mp b.g.rel.1).2
  have hzy : Z ≠ Y := by
    intro e
    exact forest_split h₁ h₂ (q.indexed_mono b.keeps hy) a.different
      (e ▸ (mem_cluster.mp hin).2)
  have hs : Z ∉ usable R.graph J U := by
    rw [a.full,mem_insert,mem_singleton]
    exact not_or.mpr ⟨hne,hzy⟩
  have hz' := (mem_cluster.mp hin).1
  have forbid := chord_separates hc a.inside a.full (mem_erase.mp hz').2
    (q.neighbors_mem hz).2 hs
  have hnot : V ∉ C := fun h =>
    forest_split h₁ h₂ hadj hvx.symm (mem_cluster.mp h).2
  have sub : C ⊆ (J.erase U).erase V :=
    fun _ h => mem_erase.mpr ⟨fun eq => hnot (eq ▸ h),(mem_cluster.mp h).1⟩
  have hxr := (cluster_connected (q.indexed T) hx _ (cluster_self _ hx) Z hin).mono
    ((remaining_le b.block_tree C).trans (remaining_mono R.graph sub))
  intro xr
  have hV : V ∉ cluster R.graph ((J.erase U).erase Z) Y :=
    fun h => forbid (xr.trans (mem_cluster.mp h).2.symm)
  have hnv : V ∉ usable R.graph J U := by
    rw [a.full,mem_insert,mem_singleton]
    exact not_or.mpr ⟨hvx,fun e => forbid (e ▸ xr)⟩
  have forbid' := chord_separates hc a.inside a.full (mem_erase.mp hv).2
    (b.block_tree hadj) hnv
  have hZ : Z ∉ cluster R.graph ((J.erase U).erase V) Y :=
    fun h => forbid' (hxr.trans (mem_cluster.mp h).2.symm)
  have hvz : V ≠ Z := fun e => hnot (e ▸ hin)
  have conn := hc.erase U a.inside
  exact (not_lt_of_ge (card_lt_card (larger_segment conn a.right.1 hz' hvz hV)).le)
    (card_lt_card (larger_segment conn a.right.1 hv hvz.symm hZ))

theorem opposed (hu : U ∈ J ∩ q.ordinary) (ha : (q.indexed H).Adj U X)
    (hn : ¬ q.Vacant T J U X) : q.Vacant T J X U := by
  rw [Vacant] at hn
  push Not at hn
  obtain ⟨Z,hz,hne,hin⟩ := hn
  intro W hw hwu hm
  obtain ⟨V,hv,hadj,hr⟩ := neighbor_of_reachable (q.indexed T) (J.erase X)
    (mem_erase.mpr ⟨hwu,(mem_cluster.mp hm).1⟩) (mem_cluster.mp hm).2.symm
  have hvx := (mem_erase.mp (mem_erase.mp hv).2).1
  have hv' := mem_erase.mpr ⟨(mem_erase.mp hv).1,(mem_erase.mp (mem_erase.mp hv).2).2⟩
  have hx := mem_erase.mpr ⟨ha.ne.symm,(mem_usable.mp (q.basis_core b.g.rel.1 b.base ha)).1⟩
  have separate := forest_split (J:=J) (q.indexed_forest b.tree.acyclic)
    (q.indexed_mono b.keeps ha) hadj hvx.symm
  let K := cluster (q.indexed T) (J.erase U) V
  have sub : K ⊆ (J.erase U).erase Z := by
    intro P hp
    refine mem_erase.mpr ⟨?_,(mem_cluster.mp hp).1⟩
    intro he
    subst P
    exact separate ((mem_cluster.mp hin).2.trans (mem_cluster.mp hp).2.symm)
  have hw' : W ∈ K := mem_cluster.mpr
    ⟨mem_erase.mpr ⟨hwu,(mem_erase.mp (mem_cluster.mp hm).1).2⟩,
      hr.symm.mono (remaining_mono _ (erase_subset_erase _ (erase_subset _ _)))⟩
  have edge : (remaining R.graph ((J.erase U).erase Z)).Adj X W :=
    ⟨(q.neighbors_mem hw).2,mem_erase.mpr ⟨hne.symm,hx⟩,sub hw'⟩
  exact b.branch_blocks hu ha hz hne hin hv' hadj hvx
    (edge.reachable.trans ((cluster_connected (q.indexed T) hv' _ hw' _ (cluster_self _ hv')).mono
      ((remaining_le b.block_tree K).trans (remaining_mono R.graph sub))))

end Straight
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.Straight.opposed
