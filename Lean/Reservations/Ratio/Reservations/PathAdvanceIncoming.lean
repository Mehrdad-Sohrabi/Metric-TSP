import Reservations.PathAdvanceOuter
import Reservations.PathAdvanceFork

/-!
# Ordinary tips reaching another owner's isolate

If a sender's tip touches another owner's isolate, it faces away from
the sender after deletion. Such a tip is not itself an owner and has
a second isolate chord.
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

theorem opposite_ends (b : q.Straight H T J)
    (edge : (q.indexed H).Adj V L)
    (hw : W ∈ J.erase V) (ne : W ≠ L)
    (reach : (remaining (q.indexed T) (J.erase V)).Reachable L W) :
    ¬ (remaining (q.indexed T) (J.erase L)).Reachable V W := by
  obtain ⟨Y,hy,adj,r⟩ := neighbor_of_reachable (q.indexed T) (J.erase V)
    (mem_erase.mpr ⟨ne,hw⟩) reach.symm
  intro away
  have sub : (J.erase V).erase L ⊆ J.erase L := erase_subset_erase _ (erase_subset _ _)
  exact forest_split (q.indexed_forest b.tree.acyclic) (q.indexed_mono b.keeps edge.symm)
    adj (mem_erase.mp (mem_erase.mp hy).2).1.symm (away.trans (r.mono (remaining_mono _ sub)))

namespace AssignedMiss
variable (a : q.AssignedMiss H T J e V L)
include a

theorem behind_tip (hw : W ∈ q.isolates J) (out : W ∉ q.stake H T J V)
    (lw : W ∈ q.neighbors L) :
    L ∈ q.ordinary ∧ ¬ (remaining (q.indexed T) (J.erase L)).Reachable V W := by
  have h := a.toArrowMiss
  obtain ⟨X,hx,vx⟩ := a.stake_chord
  rw [stake,mem_filter] at out
  have reach := not_and.mp out hw
  push Not at reach
  obtain ⟨K,hk,vk,r⟩ := reach
  have wt := mem_sdiff.mp (mem_filter.mp hw).1
  have wj := mem_erase.mpr
    ⟨show W ≠ V from fun e => wt.2 (e.symm ▸ (mem_inter.mp h.owner).2),wt.1⟩
  have eq : K = L := by_contra fun ne =>
    a.exclude_across hx vx hk vk ne wj r (q.neighbors_mem lw).2
  subst K
  exact ⟨(mem_inter.mp hk).2,opposite_ends h.b h.adj wj (q.neighbors_mem lw).2.ne.symm r⟩

theorem tip_has_another (hl : L ∈ q.ordinary)
    (out : W ∉ q.stake H T J L)
    (away : ¬ (remaining (q.indexed T) (J.erase L)).Reachable V W) :
    ∃ Z ∈ q.isolates J, Z ≠ W ∧ Z ∈ q.neighbors L := by
  have r := a.reverse hl
  by_cases vac : q.Vacant T J L V
  · have m : q.AssignedMiss H T J e L V := ⟨r,fun _ => vac⟩
    obtain ⟨Z,hz,adj⟩ := m.stake_chord
    exact ⟨Z,(mem_filter.mp hz).1,fun eq => out (eq ▸ hz),adj⟩
  rw [Vacant] at vac
  push Not at vac
  obtain ⟨Z,hz,ne,mem⟩ := vac
  obtain ⟨zj,vz⟩ := mem_cluster.mp mem
  refine ⟨Z,?_,fun eq => away (eq ▸ vz),hz⟩
  by_contra ni
  have heavy := r.b.heavy_connected r.owner (mem_erase.mp zj).2 ni
  obtain ⟨K,hk,adj,zr⟩ := neighbor_of_reachable (q.indexed H) J zj heavy.symm
  by_cases kv : K = V
  · subst K
    exact r.outside Z hz ne (mem_cluster.mpr ⟨zj,zr.symm⟩)
  exact forest_split (q.indexed_forest r.b.tree.acyclic)
    (q.indexed_mono r.b.keeps r.adj) (q.indexed_mono r.b.keeps adj)
    (Ne.symm kv) (vz.trans (zr.mono (remaining_le (q.indexed_mono r.b.keeps) _)))

theorem tip_not_owner {f : Label q.final.card}
    (d : q.AssignedMiss H T J f L K) (kv : K ≠ V)
    (hw : W ∈ q.isolates J) (lw : W ∈ q.neighbors L)
    (out : W ∉ q.stake H T J L)
    (away : ¬ (remaining (q.indexed T) (J.erase L)).Reachable V W) : False := by
  rw [stake,mem_filter] at out
  have reach := not_and.mp out hw
  push Not at reach
  obtain ⟨C,hc,adj,r⟩ := reach
  have h := d.toArrowMiss
  obtain ⟨Y,i,_⟩ := h.b.other h.owner h.adj
  have eq := (i.limited V (mem_inter.mp a.owner).1 a.toArrowMiss.adj.symm).resolve_left kv.symm
  subst Y
  have ceq := (i.limited C (mem_inter.mp hc).1 adj).resolve_right (fun e => away (e ▸ r))
  subst C
  have wt := mem_sdiff.mp (mem_filter.mp hw).1
  have wk : W ≠ K := fun e => wt.2 (e.symm ▸ (mem_inter.mp hc).2)
  have wj := mem_erase.mpr ⟨(q.neighbors_mem lw).2.ne.symm,wt.1⟩
  exact d.clear (mem_inter.mp hc).2 _ lw wk (mem_cluster.mpr ⟨wj,r⟩)

end AssignedMiss

namespace MissBatch
variable (M : q.MissBatch H T J)

theorem tip_not_double (he : e ∈ M.fiber V) : M.tip e ∉ M.doubles := by
  intro hd
  have ho := M.sub (M.double_sub hd)
  obtain ⟨f,g,ne,eq⟩ := M.pair hd
  have all : M.fiber (M.tip e) = q.linksAt H (M.tip e) := by
    have sub : M.fiber (M.tip e) ⊆ q.linksAt H (M.tip e) :=
      fun i hi => mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hi).1).1,
        by rw [(M.assigned hi).labelEq];simp⟩
    refine eq_of_subset_of_card_le sub ?_
    rw [eq,card_pair ne]
    exact q.ordinary_small M.path.g.rel.1 M.path.base (mem_inter.mp ho).1 (mem_inter.mp ho).2
  have old : e ∈ M.fiber (M.tip e) := by
    rw [all]
    exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp he).1).1,
      by rw [(M.assigned he).labelEq];simp⟩
  exact (M.assigned he).toArrowMiss.adj.ne
    ((mem_filter.mp he).2.symm.trans (mem_filter.mp old).2)

theorem fresh_tip (hu : U ∈ M.doubles) (uw : W ∈ q.stake H T J U)
    (he : e ∈ M.fiber V) (vs : V ∈ M.singles)
    (lw : W ∈ q.neighbors (M.tip e)) :
    M.tip e ∈ J ∩ q.ordinary ∧ M.tip e ∉ M.owners ∧
      ∃ Z ∈ q.isolates J, Z ≠ W ∧ Z ∈ q.neighbors (M.tip e) := by
  have a := M.assigned he
  have hw := (mem_filter.mp uw).1
  have uo := M.sub (M.double_sub hu)
  have vu : V ≠ U := fun e => (mem_sdiff.mp hu).2 (e ▸ vs)
  have out : W ∉ q.stake H T J V :=
    fun h => disjoint_left.mp (M.path.stake_disjoint a.owner uo vu) h uw
  obtain ⟨hl,away⟩ := a.behind_tip hw out lw
  have lo := mem_inter.mpr ⟨(mem_usable.mp a.toArrowMiss.usable_link).1,hl⟩
  have lu : M.tip e ≠ U := fun eq => M.tip_not_double he (eq.symm ▸ hu)
  have out' : W ∉ q.stake H T J (M.tip e) :=
    fun h => disjoint_left.mp (M.path.stake_disjoint lo uo lu) h uw
  refine ⟨lo,?_,a.tip_has_another hl out' away⟩
  intro owner
  obtain ⟨f,hf⟩ := (mem_filter.mp owner).2
  have d := M.assigned hf
  have kv : M.tip f ≠ V := by
    intro eq
    have same : f = e := Sym2.map.injective q.U_inj (by
      rw [d.labelEq,a.labelEq,eq,Sym2.eq_swap])
    subst f
    exact a.toArrowMiss.adj.ne ((mem_filter.mp he).2.symm.trans (mem_filter.mp hf).2)
  exact a.tip_not_owner d kv hw lw out' away

end MissBatch
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.MissBatch.fresh_tip
