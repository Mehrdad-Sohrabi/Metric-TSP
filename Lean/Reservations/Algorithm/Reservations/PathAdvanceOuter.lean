import Reservations.PathAdvanceBackwards

/-!
# Which vertices can see the terminal opposite a sender?

Write V for the sender, X for its own isolate and L for the other end
of its missed link. A chord from V to a different isolate W cannot also
contact L. If L is a pole, it sees X, and then no ordinary vertex except
V can see X.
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

namespace AssignedMiss
variable (a : q.AssignedMiss H T J e V L)
include a

theorem opposite_terminal (hl : L ∉ q.ordinary) : L ∈ q.twoTerminals J := by
  have h := a.toArrowMiss
  exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(mem_usable.mp h.usable_link).1,hl⟩,
    fun hi => q.isolate_no_heavy h.b.g.rel.1 h.b.base hi h.adj.symm⟩

theorem exclude_across (hx : X ∈ q.stake H T J V) (vx : X ∈ q.neighbors V)
    (hk : K ∈ J ∩ q.ordinary) (vk : (q.indexed H).Adj V K) (ne : K ≠ L)
    (hd : D ∈ J.erase V) (rd : (remaining (q.indexed T) (J.erase V)).Reachable K D) :
    ¬ R.graph.Adj L D := by
  intro edge
  have h := a.toArrowMiss
  obtain ⟨Y,i,_⟩ := h.b.other h.owner h.adj
  have eq := (i.limited K (mem_inter.mp hk).1 vk).resolve_left ne
  subst Y
  obtain ⟨xi,below⟩ := mem_filter.mp hx
  have noncore : X ∉ usable R.graph J V := fun e =>
    disjoint_left.mp (mem_filter.mp xi).2 (usable_symm i.inside e) (mem_inter.mp h.owner).2
  have sep := chord_separates (mem_filter.mp h.b.g.rel.1).2 i.inside i.full
    (mem_sdiff.mp (mem_filter.mp xi).1).1 (q.neighbors_mem vx).2 noncore
  let A := cluster (q.indexed T) (J.erase V) K
  have sub : A ⊆ (J.erase V).erase X := fun Z hz => mem_erase.mpr
    ⟨fun eq => below K hk vk (eq ▸ (mem_cluster.mp hz).2),(mem_cluster.mp hz).1⟩
  have reach := (cluster_connected (q.indexed T) i.right.1 K (cluster_self _ i.right.1)
    D (mem_cluster.mpr ⟨hd,rd⟩)).mono ((remaining_le h.b.block_tree A).trans (remaining_mono _ sub))
  have step : (remaining R.graph ((J.erase V).erase X)).Adj L D :=
    ⟨edge,mem_erase.mpr ⟨fun eq => noncore (eq ▸ h.usable_link),i.flip.right.1⟩,
      sub (mem_cluster.mpr ⟨hd,rd⟩)⟩
  exact sep (step.reachable.trans reach.symm)

theorem opposite_no_large (hx : X ∈ q.stake H T J V) (vx : X ∈ q.neighbors V)
    (hw : W ∈ q.isolates J) (vw : W ∈ q.neighbors V)
    (out : W ∉ q.stake H T J V) : ¬ R.graph.Adj L W := by
  rw [stake,mem_filter] at out
  have side := not_and.mp out hw
  push Not at side
  obtain ⟨K,hk,vk,r⟩ := side
  have wj : W ∈ J.erase V := mem_erase.mpr
    ⟨(q.neighbors_mem vw).2.ne.symm,(mem_sdiff.mp (mem_filter.mp hw).1).1⟩
  have ne : K ≠ L := by
    intro eq
    subst K
    have lo := (mem_inter.mp hk).2
    have wl : W ≠ L := fun eq => (mem_sdiff.mp (mem_filter.mp hw).1).2 (eq.symm ▸ lo)
    exact a.clear lo W vw wl (mem_cluster.mpr ⟨wj,r⟩)
  exact a.exclude_across hx vx hk vk ne wj r

theorem pole_sees_own (hl : L ∉ q.ordinary) (sole : q.stake H T J V = {X}) :
    R.graph.Adj L X := by
  have h := a.toArrowMiss
  have pole := a.opposite_terminal hl
  obtain ⟨D,hd⟩ := card_pos.mp (h.b.only_pair.direct_pos (inside_pair pole))
  have di := h.b.direct_isolate pole hd
  have link := (mem_usable.mp (mem_inter.mp hd).1).2.1
  have mem : D ∈ q.stake H T J V := by
    refine mem_filter.mpr ⟨di,?_⟩
    intro K hk vk rd
    have ne : K ≠ L := fun eq => hl (eq ▸ (mem_inter.mp hk).2)
    obtain ⟨A,ha,va⟩ := a.stake_chord
    have dj := mem_sdiff.mp (mem_filter.mp di).1
    have dm : D ∈ J.erase V :=
      mem_erase.mpr ⟨fun eq => dj.2 (eq.symm ▸ (mem_inter.mp h.owner).2),dj.1⟩
    exact a.exclude_across ha va hk vk ne dm rd link
  rw [sole,mem_singleton] at mem
  exact mem ▸ link

theorem pole_separates (hl : L ∉ q.ordinary) (sole : q.stake H T J V = {X})
    (hw : W ∈ q.isolates J) (vw : W ∈ q.neighbors V) (xw : X ≠ W)
    (hy : Y ∈ J ∩ q.ordinary) (yv : Y ≠ V) : ¬ R.graph.Adj X Y := by
  intro edge
  have h := a.toArrowMiss
  have b := h.b
  have ix : X ∈ q.stake H T J V := by rw [sole]; exact mem_singleton_self _
  have xt := mem_sdiff.mp (mem_filter.mp (mem_filter.mp ix).1).1
  have wt := mem_sdiff.mp (mem_filter.mp hw).1
  have path := component_connected b.ordinary_string Y hy V h.owner
  obtain ⟨K,hk,adj,r⟩ := neighbor_of_reachable (core R.graph J) (J ∩ q.ordinary)
    (mem_erase.mpr ⟨yv,hy⟩) path
  have k := (mem_erase.mp hk).2
  have kv := ((b.full h.owner).2.2 K (mem_inter.mp k).1).mpr
    (mem_usable.mpr ⟨(mem_inter.mp k).1,adj⟩)
  obtain ⟨Z,i,_⟩ := b.other h.owner h.adj
  have eq := (i.limited K (mem_inter.mp k).1 kv).resolve_left
    (fun e => hl (e ▸ (mem_inter.mp k).2))
  subst Z
  have noncore : W ∉ usable R.graph J V := fun e =>
    disjoint_left.mp (mem_filter.mp hw).2 (usable_symm i.inside e) (mem_inter.mp h.owner).2
  have sep := chord_separates (mem_filter.mp b.g.rel.1).2 i.inside i.full wt.1
    (q.neighbors_mem vw).2 noncore
  let A := (J.erase V).erase W
  have sub : (J ∩ q.ordinary).erase V ⊆ A := fun D hd => mem_erase.mpr
    ⟨fun e => wt.2 (e ▸ (mem_inter.mp (mem_erase.mp hd).2).2),
      mem_erase.mpr ⟨(mem_erase.mp hd).1,(mem_inter.mp (mem_erase.mp hd).2).1⟩⟩
  have reach : (remaining R.graph A).Reachable Y K :=
    r.mono ((Residual.remaining_le core_le _).trans (remaining_mono _ sub))
  have xm : X ∈ A := mem_erase.mpr ⟨xw,mem_erase.mpr
    ⟨fun eq => xt.2 (eq.symm ▸ (mem_inter.mp h.owner).2),xt.1⟩⟩
  have start : (remaining R.graph A).Adj L X :=
    ⟨a.pole_sees_own hl sole,mem_erase.mpr ⟨fun e => noncore (e ▸ h.usable_link),i.flip.right.1⟩,xm⟩
  have nextEdge : (remaining R.graph A).Adj X Y := ⟨edge,xm,sub (mem_erase.mpr ⟨yv,hy⟩)⟩
  exact sep (start.reachable.trans (nextEdge.reachable.trans reach))

end AssignedMiss
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.AssignedMiss.pole_separates
