import Reservations.PathAdvanceTraceSegment

/-!
# Ordering strict separators along a trace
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
variable {G : SimpleGraph (Piece n)}

namespace StrictlyBetween
variable (v : StrictlyBetween G J U Z V)
include v

theorem fork (zj : Z ∈ J) (wj : W ∈ J.erase V)
    (uw : (remaining G (J.erase V)).Reachable U W)
    (conn : connectedOn G J) :
    (remaining G (J.erase W)).Reachable V Z := by
  have zv := mem_erase.mpr ⟨v.2.2.1.symm,zj⟩
  obtain ⟨D,hd,vd,zd⟩ := neighbor_of_reachable G J zv (conn Z zj V v.1)
  have sub : cluster G (J.erase V) Z ⊆ J.erase W := by
    intro A ha
    refine mem_erase.mpr ⟨?_,(mem_erase.mp (mem_cluster.mp ha).1).2⟩
    intro eq
    subst A
    exact v.2.2.2 (uw.trans (mem_cluster.mp ha).2.symm)
  have d : D ∈ cluster G (J.erase V) Z := mem_cluster.mpr ⟨hd,zd⟩
  have link : (remaining G (J.erase W)).Adj V D :=
    ⟨vd,mem_erase.mpr ⟨(mem_erase.mp wj).1.symm,v.1⟩,sub d⟩
  exact link.reachable.trans ((cluster_connected G zv _ d _ (cluster_self _ zv)).mono
    (remaining_mono _ sub))

theorem before (conn : connectedOn G J) (uj : U ∈ J)
    (w : StrictlyBetween G J U V W) : StrictlyBetween G J U Z W := by
  have uw : W ∈ cluster G (J.erase V) U := by
    by_contra miss
    have h₁ := card_lt_card (larger_segment conn uj v.1 w.2.2.1 miss)
    have h₂ := card_lt_card (larger_segment conn uj w.1 w.2.2.1.symm
      (fun h => w.2.2.2 (mem_cluster.mp h).2))
    exact h₁.not_ge h₂.le
  refine ⟨w.1,w.2.1,fun eq => v.2.2.2 (eq ▸ (mem_cluster.mp uw).2),?_⟩
  exact fun h => w.2.2.2 (v.reached h)

theorem closer (conn : connectedOn G J) (uj : U ∈ J) :
    (cluster G (J.erase V) U).card < (cluster G (J.erase Z) U).card :=
  card_lt_card (larger_segment conn uj v.1 v.2.2.1.symm
    (fun h => v.2.2.2 (mem_cluster.mp h).2))

end StrictlyBetween

namespace BranchForest
variable (b : q.BranchForest H T J)
include b

theorem nonisolate_link (hu : U ∈ J \ q.isolates J) (main : ¬q.MainContact H T J U)
    (he : (q.indexed T).Adj U V) (wi : W ∉ q.isolates J)
    (r : (remaining (q.indexed T) (J.erase U)).Reachable W V) :
    (q.indexed H).Adj U V := by
  by_contra no
  have eq : q.indexed T = q.indexed (H ∪ (T \ H)) := by rw [union_sdiff_of_subset b.keeps]
  rw [eq] at he
  have hV : V ∈ q.isolates J ∧ ∃ C, q.AttachedAt H T J C U ∧ V ∈ C := by
    by_contra hn
    exact main ⟨hu,V,(q.indexed_union he).resolve_left no,hn⟩
  obtain ⟨_,C,hc,hv⟩ := hV
  apply wi
  apply component_sub hc.1
  refine propagate_reachable r.symm (fun D => D ∈ C) hv ?_
  rintro X Y hx ⟨hxy,_,hy⟩
  rw [eq] at hxy
  have hk := (q.indexed_union hxy).resolve_left
    (q.isolate_no_heavy b.rel.1 b.base (component_sub hc.1 hx))
  by_cases yi : Y ∈ q.isolates J
  · exact component_adj hc.1 hx yi hk
  have hm : (X,Y) ∈ q.attachments H T J C := directed_mem.mpr
    ⟨hx,mem_sdiff.mpr ⟨(mem_erase.mp hy).2,yi⟩,hk⟩
  obtain ⟨A,_,ha⟩ := hc.2.2
  obtain ⟨f,hf⟩ := card_eq_one.mp hc.2.1
  rw [hf] at hm ha
  exact ((mem_erase.mp hy).1
    (Prod.mk.inj ((mem_singleton.mp hm).trans (mem_singleton.mp ha).symm)).2).elim

theorem tree_connected : connectedOn (q.indexed T) J :=
  q.block_spanning (mem_filter.mp b.rel.1).1 b.tree

end BranchForest
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.BranchForest.nonisolate_link
