import Reservations.PathAdvanceBranchCore
import Reservations.PathAdvanceHeight
import Reservations.PathMainStops

/-!
# Orienting failed candidates on a heavy forest

Even with multiple components and cycles, an ordinary to ordinary
failure can be oriented towards a branch containing no other neighbor
of the owner. No chord condition is needed for a terminal tip.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J I : Finset (Piece n)} {U V W X Y Z L P K D : Piece n}
  {H T : Labels q.final.card} {e : Label q.final.card}

structure BranchForest (q : Schedule R R.children) (H T : Labels q.final.card)
    (J : Finset (Piece n)) : Prop where
  rel : q.relevant J
  first : q.First H J
  tree : Forest T (q.blockEdges J)
  keeps : H ⊆ T

namespace BranchForest
variable (b : q.BranchForest H T J)
include b

theorem base : Forest H (q.heavyPool J) := b.first.1

theorem other (full : Residual.FullAt R.graph (q.indexed H) J U) (he : (q.indexed H).Adj U X) :
    ∃ Y, Interior R.graph (q.indexed H) J U X Y ∧ (q.indexed H).Adj U Y :=
  full.has_other (q.indexed_forest b.base.acyclic)
    (mem_usable.mp (q.basis_core b.rel.1 b.base he)).1 he

theorem block_tree : q.indexed T ≤ R.graph :=
  q.indexed_le (b.tree.sub.trans (q.block_sub J))

theorem branch_blocks (full : Residual.FullAt R.graph (q.indexed H) J U) (ha : (q.indexed H).Adj U X)
    (hz : Z ∈ q.neighbors U) (hne : Z ≠ X)
    (hin : Z ∈ cluster (q.indexed T) (J.erase U) X)
    (hv : V ∈ J.erase U) (hadj : (q.indexed T).Adj U V) (hvx : V ≠ X) :
    ¬ (remaining R.graph ((J.erase U).erase Z)).Reachable X V := by
  obtain ⟨Y,a,hy⟩ := b.other full ha
  let C := cluster (q.indexed T) (J.erase U) X
  have hx := a.flip.right.1
  have h₁ := q.indexed_forest b.tree.acyclic
  have h₂ := q.indexed_mono b.keeps ha
  have hc := (mem_filter.mp b.rel.1).2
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

theorem opposed (full : Residual.FullAt R.graph (q.indexed H) J U) (ha : (q.indexed H).Adj U X)
    (hn : ¬ q.Vacant T J U X) : q.Vacant T J X U := by
  rw [Vacant] at hn
  push Not at hn
  obtain ⟨Z,hz,hne,hin⟩ := hn
  intro W hw hwu hm
  obtain ⟨V,hv,hadj,hr⟩ := neighbor_of_reachable (q.indexed T) (J.erase X)
    (mem_erase.mpr ⟨hwu,(mem_cluster.mp hm).1⟩) (mem_cluster.mp hm).2.symm
  have hvx := (mem_erase.mp (mem_erase.mp hv).2).1
  have hv' := mem_erase.mpr ⟨(mem_erase.mp hv).1,(mem_erase.mp (mem_erase.mp hv).2).2⟩
  have hx := mem_erase.mpr ⟨ha.ne.symm,(mem_usable.mp (q.basis_core b.rel.1 b.base ha)).1⟩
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
  exact b.branch_blocks full ha hz hne hin hv' hadj hvx
    (edge.reachable.trans ((cluster_connected (q.indexed T) hv' _ hw' _ (cluster_self _ hv')).mono
      ((remaining_le b.block_tree K).trans (remaining_mono R.graph sub))))

end BranchForest

structure BranchArrow (q : Schedule R R.children) (H T : Labels q.final.card)
    (J : Finset (Piece n)) (e : Label q.final.card) (U X : Piece n) : Prop where
  b : q.BranchForest H T J
  owner : U ∈ J ∩ q.ordinary
  edge : e ∈ H \ q.trialEdges T J
  labelEq : Sym2.map q.U e = s(U,X)
  clear : X ∈ q.ordinary → q.Vacant T J U X

theorem BranchForest.assign (b : q.BranchForest H T J) (he : e ∈ H \ q.trialEdges T J) :
    ∃ U X, q.BranchArrow H T J e U X := by
  obtain ⟨U,X,hu,_,h,_⟩ := q.good_end b.rel.1 (b.base.sub (mem_sdiff.mp he).1) T
  have h₀ : e ∈ q.linksAt H U := mem_filter.mpr ⟨(mem_sdiff.mp he).1,by rw [h];simp⟩
  obtain ⟨Y,_,ha,eq⟩ := q.linksAt_other (b.base.sub.trans inter_subset_right) h₀
  have heq : X = Y := by
    rcases Sym2.eq_iff.mp (h.symm.trans eq) with h|h
    · exact h.2
    exact (ha.ne h.1).elim
  subst Y

  by_cases ho : X ∈ q.ordinary
  · by_cases v : q.Vacant T J U X
    · exact ⟨U,X,b,hu,he,h,fun _ => v⟩
    have hx := (mem_usable.mp (q.basis_core b.rel.1 b.base ha)).1
    have full := candidate_full b.rel.1 b.base b.tree b.keeps hu he h ha (.inl ho)
    exact ⟨X,U,b,mem_inter.mpr ⟨hx,ho⟩,he,h.trans Sym2.eq_swap,fun _ => b.opposed full ha v⟩
  exact ⟨U,X,b,hu,he,h,fun h' => (ho h').elim⟩

namespace BranchArrow
variable (a : q.BranchArrow H T J e U X)
include a

theorem adj : (q.indexed H).Adj U X := by
  have h₀ : e ∈ q.linksAt H U := mem_filter.mpr ⟨(mem_sdiff.mp a.edge).1,by rw [a.labelEq];simp⟩
  obtain ⟨Y,_,ha,eq⟩ := q.linksAt_other (a.b.base.sub.trans inter_subset_right) h₀
  rcases Sym2.eq_iff.mp (a.labelEq.symm.trans eq) with h|h
  · exact h.2.symm ▸ ha
  exact (ha.ne h.1).elim

theorem usable_link : X ∈ usable R.graph J U :=
  q.basis_core a.b.rel.1 a.b.base a.adj

end BranchArrow
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.BranchForest.assign
