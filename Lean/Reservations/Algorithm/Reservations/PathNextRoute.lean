import Reservations.PathNextArrow

/-!
# §6.7. The far branch of every failed edge contains a pole

Cross the heavy component after deleting its owner using a usable
edge. It must leave from a terminal. This gives a route to all other
terminals that avoids the owner and any other nonisolated neighbour.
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

namespace ArrowMiss
variable (a : q.ArrowMiss H T J e U X)
include a

theorem side_pole : ∃ V ∈ q.twoTerminals J, V ∈ cluster (q.indexed H) (J.erase U) X := by
  let D := cluster (q.indexed H) (J.erase U) X
  have hx : X ∈ J.erase U := mem_erase.mpr ⟨a.adj.ne.symm,(mem_usable.mp a.usable_link).1⟩
  have hu := mem_inter.mp a.owner
  have h := a.b.g
  have no (V) (hv : V ∈ D) : V ∉ q.isolates J := by
    have hx' : X ∉ q.isolates J := fun hi => q.isolate_no_heavy h.rel.1 a.b.base hi a.adj.symm
    exact propagate_reachable (mem_cluster.mp hv).2 (fun W => W ∉ q.isolates J) hx'
      (fun _ _ _ he hi => q.isolate_no_heavy h.rel.1 a.b.base hi he.1.symm)
  obtain ⟨W,hw⟩ := card_pos.mp ((by decide : 0 < 2).trans_le h.many)
  have hw' : W ∈ J.erase U := mem_erase.mpr ⟨fun e =>
    (mem_sdiff.mp (mem_filter.mp hw).1).2 (e.symm ▸ hu.2),(mem_sdiff.mp (mem_filter.mp hw).1).1⟩
  have hs : D ⊂ J.erase U := ⟨fun _ hv => (mem_cluster.mp hv).1,fun sub => no W (sub hw') hw⟩
  obtain ⟨V,hv,Y,hy,hvy,hn⟩ := cross_of_connected
    ((mem_filter.mp h.rel.1).2.core_biconnected.erase U hu.1) hs ⟨X,cluster_self _ hx⟩
  have hv' := (mem_cluster.mp hv).1
  refine ⟨V,mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(mem_erase.mp hv').2,?_⟩,no V hv⟩,hv⟩
  intro ho
  have edge : (q.indexed H).Adj V Y :=
    ((a.b.full (mem_inter.mpr ⟨(mem_erase.mp hv').2,ho⟩)).2.2 _ (mem_erase.mp hy).2).mpr
      (mem_usable.mpr ⟨(mem_erase.mp hy).2,hvy⟩)
  exact hn (mem_cluster.mpr ⟨hy,(mem_cluster.mp hv).2.trans
    (Adj.reachable (show (remaining (q.indexed H) (J.erase U)).Adj V Y from ⟨edge,hv',hy⟩))⟩)

theorem to_terminal (hz : Z ∈ q.neighbors U) (hzx : Z ≠ X) (hzn : Z ∉ q.isolates J)
    (hv : V ∈ q.terminals J) (hvz : V ≠ Z) :
    (remaining R.graph ((J.erase U).erase Z)).Reachable X V := by
  obtain ⟨W,hw,hd⟩ := a.side_pole
  have hx : X ∈ J.erase U := mem_erase.mpr ⟨a.adj.ne.symm,(mem_usable.mp a.usable_link).1⟩
  have sub : cluster (q.indexed H) (J.erase U) X ⊆ (J.erase U).erase Z :=
    fun _ hv => mem_erase.mpr ⟨fun eq => a.outside Z hz hzx (eq ▸ hv),(mem_cluster.mp hv).1⟩
  have hr := cluster_connected (q.indexed H) hx X (cluster_self _ hx) W hd
  exact (hr.mono ((remaining_le a.b.le _).trans (remaining_mono _ sub))).trans
    (a.b.g.pole_path (mem_inter.mp a.owner).2 hzn hw (fun eq => a.outside Z hz hzx (eq ▸ hd)) hv hvz)

end ArrowMiss
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.ArrowMiss.to_terminal
